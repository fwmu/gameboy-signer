# The link cable, from a computer

`main.py` turns a Raspberry Pi Pico into the other side of the Game Boy's link cable. [The page](https://ratsdk.fun/gameboy/) talks to it over USB, in
Chrome or Edge: it gives the Game Boy a transaction, and sends it once the Game Boy has signed.

**Nobody has tried this with a real console yet.** It is tested against a model of the link port, and in an emulator.

1. Put MicroPython on the Pico, and copy `main.py` onto it, for example with Thonny.
2. Cut a Game Boy Color link cable and find its wires with a multimeter. The colours differ from cable to cable.

| Pico | Game Boy Color |
|---|---|
| GP2 | clock (SC) |
| GP3 | serial in (SI) |
| GP4 | serial out (SO) |
| GND | ground |

   The Game Boy Color works with 5 V and the Pico with 3.3 V. **Put a level shifter between them**, or the Pico can break. Leave the cable's 5 V wire alone.
   A cable crosses SI and SO, so check at the plug that goes into the Game Boy.
3. Put the ROM from the page on a flash cartridge. It has the key of your browser in it.
4. On the page, press Connect. Choose what to send. On the Game Boy, pick "From the link cable".

Use test SOL. Nobody has audited any of this.
